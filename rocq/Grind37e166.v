Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 81). *)
Lemma NUM69X763 : 325197959 = 2 * 162598978 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
