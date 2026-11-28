Require Import Arith Lia.
Require Import Grind32h.
Lemma P64u3074 : 1 <= 261712073.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P64u3066 : 1 <= 34080800.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
