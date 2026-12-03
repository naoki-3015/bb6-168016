Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 416). *)
Lemma NUM78X1628 : 1412820267 = 1412820269 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
