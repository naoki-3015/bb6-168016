Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 456). *)
Lemma NUM75X1059 : 69744182 = 69744184 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
