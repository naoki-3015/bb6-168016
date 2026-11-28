Require Import Arith Lia.
Require Import Grind32h.
Lemma P64s3070 : 37070930 + 1 <= 68161604.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
