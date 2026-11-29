Require Import Arith Lia.
Require Import Grind37h.
Lemma P69s3159 : 334327249 <= 379530113.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
