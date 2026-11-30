Require Import Arith Lia.
Require Import Grind41h.
Lemma P73s11 : 157088076848 <= 157288989892.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
