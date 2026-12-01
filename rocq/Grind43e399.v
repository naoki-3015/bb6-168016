Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 458). *)
Lemma NUM75X1068 : 69744182 = S 69744181.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
