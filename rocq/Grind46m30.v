Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s10064 : 5809681944 + 2 <= 25036284022.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s3846 : 19674879 <= 23884068.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
