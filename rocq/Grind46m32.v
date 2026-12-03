Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s26480 : 5834948036 + 2 <= 20597272982.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s7757 : 1816617 + 1 <= 23618086.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
