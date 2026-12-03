Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s3859 : 159702752 + 1 <= 271052974.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
