Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 113). *)
Lemma NUM76X342 : 3782172540 = 3782172541 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
