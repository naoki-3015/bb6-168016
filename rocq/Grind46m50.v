Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s5061 : 3121228747 <= 4103959851.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s3234 : 4331235 + 1 <= 18025674.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
