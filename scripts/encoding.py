"""Read the labelled arc coordinates used in the submitted records."""


def bit(i, j):
    """An adjacent pair of bits stores the two possible directions."""
    if i < j:
        return j * (j - 1) + 2 * i
    return i * (i - 1) + 2 * j + 1


def edges(n, word):
    return [(i, j) for i in range(n) for j in range(n)
            if i != j and word >> bit(i, j) & 1]
