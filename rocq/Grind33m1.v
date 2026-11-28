Require Import Arith Lia.
Require Import Grind33h.
Lemma P65s15 : 521506690 + 1 <= 739869488.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P65s7 : 34080800 + 1 <= 37351353.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
