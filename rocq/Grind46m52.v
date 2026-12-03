Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s10051 : 3001648825 <= 3368030172.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s21802 : 14084729 <= 16488308.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
