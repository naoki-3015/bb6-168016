Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 233). *)
Lemma NUM72X366 : 60271750 = S 60271749.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
