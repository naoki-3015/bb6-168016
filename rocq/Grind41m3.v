Require Import Arith Lia.
Require Import Grind41h.
Lemma P73u11 : 1 <= 157088076848.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
