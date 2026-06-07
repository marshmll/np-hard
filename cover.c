/*
 * cover.c
 * Implementação gulosa (greedy) de coberturas do tipo C(25, 15, t).
 * Encontra um conjunto de blocos de tamanho BLOCK_SIZE cujos t-subconjuntos
 * cobrem todos os t-subconjuntos C(25, t) de um UNIVERSE_SIZE.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#define UNIVERSE_SIZE 25
#define BLOCK_SIZE 15

static uint64_t binom[32][32];

/* Pré-calcula as combinações C(n, k) usando o Triângulo de Pascal */
static void init_binom(void)
{
    for (int n = 0; n < 32; n++)
    {
        binom[n][0] = 1;
        for (int k = 1; k <= n; k++)
            binom[n][k] = binom[n - 1][k - 1] + binom[n - 1][k];
    }
}

/* Truque de Gosper (Gosper's Hack):
 * Obtém a próxima máscara de bits em ordem lexicográfica contendo
 * exatamente o mesmo número de bits ativos.
 */
static inline uint32_t gosper_next(uint32_t mask)
{
    uint32_t lsb = mask & (0u - mask);
    uint32_t ripple = mask + lsb;
    return ripple | (((ripple ^ mask) >> 2) / lsb);
}

/* Mapeamento bijetivo que converte um subconjunto no seu índice colexicográfico */
static inline uint64_t colex_rank(uint32_t set)
{
    uint64_t rank = 0;
    for (int j = 1; set; j++)
    {
        int active_bit_pos = __builtin_ctz(set);
        rank += binom[active_bit_pos][j];
        set &= set - 1; // Remove o bit ativo menos significativo
    }
    return rank;
}

/* Ativa um bit na posição especificada dentro do vetor de bits (bitset) */
static inline void bset(uint64_t *bitset, uint64_t idx)
{
    bitset[idx >> 6] |= 1ull << (idx & 63);
}

/* Verifica se um bit está ativo na posição especificada */
static inline int bget(const uint64_t *bitset, uint64_t idx)
{
    return (bitset[idx >> 6] >> (idx & 63)) & 1u;
}

/* Extrai os índices de todos os bits ativos para um array e retorna a quantidade */
static inline int extract_positions(uint32_t set, int *positions)
{
    int count = 0;

    while (set)
    {
        positions[count++] = __builtin_ctz(set);
        set &= set - 1;
    }

    return count;
}

/* Mapeia (dispersa) uma máscara local para as posições globais correspondentes no universo */
static inline uint32_t scatter(uint32_t local_mask, const int *positions)
{
    uint32_t result = 0;

    while (local_mask)
    {
        const int local_bit_pos = __builtin_ctz(local_mask);
        result |= 1u << positions[local_bit_pos];
        local_mask &= local_mask - 1;
    }

    return result;
}

/* Marca todos os t-subconjuntos de um bloco como cobertos e retorna a quantidade de novas
 * coberturas */
static uint64_t mark_block(uint32_t block, int subset_size, uint64_t *covered)
{
    int pos[UNIVERSE_SIZE];
    const int size = extract_positions(block, pos);

    uint64_t new_count = 0;
    const uint32_t limit = 1u << size;
    const uint32_t initial_mask = (1u << subset_size) - 1;

    for (uint32_t lm = initial_mask; lm < limit; lm = gosper_next(lm))
    {
        const uint32_t mapped_subset = scatter(lm, pos);
        const uint64_t rank = colex_rank(mapped_subset);

        const int is_covered = bget(covered, rank);

        if (!is_covered)
        {
            bset(covered, rank);
            new_count++;
        }
    }

    return new_count;
}

/* Expande um conjunto semente de forma gulosa até formar um bloco completo */
static uint32_t grow_greedy(uint32_t seed, int subset_size, const uint64_t *covered)
{
    uint32_t block = seed;
    int pos[UNIVERSE_SIZE];
    int size = extract_positions(block, pos);

    while (size < BLOCK_SIZE)
    {
        // O máximo real de C(n, k) para blocos de 14 elementos é
        // qunado k = n / 2, aqui, é de 3432. Arredondando para 4096.
        uint32_t precomp[4096];
        int num_subsets = 0;

        const uint32_t limit = 1u << size;
        const uint32_t initial_mask = (1u << (subset_size - 1)) - 1;

        // Computamos todos os (t-1)-subconjuntos
        for (uint32_t lm = initial_mask; lm < limit; lm = gosper_next(lm))
        {
            uint32_t mapped_comb = scatter(lm, pos);
            precomp[num_subsets++] = mapped_comb;
        }

        int best_elem = -1;
        int best_gain = -1;

        // Para cada elemento candidato no universo
        for (int elem = 0; elem < UNIVERSE_SIZE; elem++)
        {
            // Ignoramos os já presentes
            int is_present = (block >> elem) & 1;
            if (is_present)
            {
                continue;
            }

            // Geramos um conjunto unitário para o elemento
            const uint32_t elem_mask = 1u << elem;
            int current_gain = 0;

            // Para todos os (t-1)-subconjuntos, verificamos em qual deles
            // o candidado gera maior ganho local
            for (int i = 0; i < num_subsets; i++)
            {
                // OR bitwise é a união dos (t-1)-subconjunto com o candidato
                const uint32_t new_subset = precomp[i] | elem_mask;
                const uint64_t colex_idx = colex_rank(new_subset);

                // Checa no vetor global se este conjunto já foi coberto por outros blocos
                // anteriormente
                int is_covered = bget(covered, colex_idx);

                // Se ainda não estiver coberto, este elemento candidato ganha um ponto a favor
                if (!is_covered)
                {
                    current_gain++;
                }
            }

            // Após testar o candidato contra todos os subconjuntos, verifica se ele quebrou o
            // recorde
            if (current_gain > best_gain)
            {
                best_gain = current_gain;
                best_elem = elem;
            }
        }

        // Insere o número do elemento vencedor na lista de posições do bloco e aumenta o tamanho
        pos[size++] = best_elem;

        // Ativa fisicamente o bit correspondente ao vencedor na máscara geral do bloco
        block |= 1u << best_elem;
    }

    // Devolve o bloco completamente preenchido com 15 elementos para a função principal
    return block;
}

/* Laço principal para gerar a cobertura dos subconjuntos para um 't' específico */
static void cover(int subset_size)
{
    const uint64_t total_subsets = binom[UNIVERSE_SIZE][subset_size];
    const size_t num_words = (total_subsets + 63) / 64;
    uint64_t *covered = calloc(num_words, sizeof(uint64_t));

    size_t num_blocks = 0;
    uint64_t num_covered = 0;

    clock_t t0 = clock();

    const uint32_t limit = 1u << UNIVERSE_SIZE;
    const uint32_t initial_seed = (1u << subset_size) - 1;

    for (uint32_t seed = initial_seed; seed < limit; seed = gosper_next(seed))
    {
        const uint64_t seed_idx = colex_rank(seed);

        const int is_covered = bget(covered, seed_idx);

        if (is_covered)
        {
            continue;
        }

        const uint32_t new_block = grow_greedy(seed, subset_size, covered);
        num_covered += mark_block(new_block, subset_size, covered);

        num_blocks++;
    }

    const double elapsed = (double)(clock() - t0) / CLOCKS_PER_SEC;
    const uint64_t block_combinations = binom[BLOCK_SIZE][subset_size];
    const uint64_t lower_bound = (total_subsets + block_combinations - 1) / block_combinations;
    const double ratio = (double)num_blocks / lower_bound;

    printf("  PROG t=%2d | t-subconj=%9lu | blocos=%8zu | LB_volume=%8lu | "
           "razao=%.2fx | cobertos=%lu%s | %6.2fs\n",
           subset_size, total_subsets, num_blocks, lower_bound, ratio, num_covered,
           (num_covered == total_subsets ? " OK" : " FALHA"), elapsed);

    free(covered);
}

int main(void)
{
    init_binom();

    printf("PROGRAMA 1: geracao das combinacoes\n");
    for (int t = 15; t >= 11; t--)
    {
        printf("  |S_%d| = %lu\n", t, binom[UNIVERSE_SIZE][t]);
    }

    printf("\n== PROGRAMAS 2..5: cobertura  (modo: GULOSO) ==\n");
    for (int t = 14; t >= 11; t--)
    {
        cover(t);
    }

    return 0;
}