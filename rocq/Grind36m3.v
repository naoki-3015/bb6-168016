Require Import Arith Lia.
Require Import Grind36h.
Lemma P68u3551 : 1 <= 3801089624.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P68s3530 : 3222576 + 1 <= 18363890.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
