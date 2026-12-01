Require Import Arith Lia.
Require Import Grind42h.
Lemma P74u4577 : 1 <= 11736964961.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P74s7016 : 14203613 <= 17561406.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
