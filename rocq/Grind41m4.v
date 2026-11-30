Require Import Arith Lia.
Require Import Grind41h.
Lemma P73s7 : 11147023756 + 1 <= 11347936801.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
