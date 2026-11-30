Require Import Arith Lia.
Require Import Grind40h.
Lemma P72s5190 : 121376463 + 2 <= 2521244546.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
