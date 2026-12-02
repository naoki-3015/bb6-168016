Require Import Arith Lia.
Require Import Grind44h.
Lemma P76s2255 : 3200414841 + 2 <= 3782172540.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
