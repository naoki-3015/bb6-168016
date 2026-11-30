Require Import Arith Lia.
Require Import Grind41h.
Lemma P73s15 : 183246447610 + 1 <= 314176153700.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
