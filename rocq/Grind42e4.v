Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 101). *)
Lemma NUM74X975 : 1522816570 = 1522816571 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
