Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 77). *)
Lemma NUM69X764 : 325197964 = 2 * 162598978 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
