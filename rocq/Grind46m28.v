Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s33721 : 28656389833 <= 31696360191.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s26451 : 19816596 <= 24069269.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
