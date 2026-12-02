Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 112). *)
Lemma NUM76X352 : 3782172542 = S 3782172541.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
