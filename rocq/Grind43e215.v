Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 292). *)
Lemma NUM75X2007 : 260327118 = S 260327117.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
