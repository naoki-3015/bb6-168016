Require Import Arith Lia.
Require Import Grind46h.
Lemma P78u5061 : 1 <= 3121228747.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s15292 : 3164688 + 1 <= 15867316.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
