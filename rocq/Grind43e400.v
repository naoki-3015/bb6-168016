Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 459). *)
Lemma NUM75X1064 : 69744180 = 69744182 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
