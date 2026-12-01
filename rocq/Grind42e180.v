Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 260). *)
Lemma NUM74X465 : 50971802 = 50971804 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
