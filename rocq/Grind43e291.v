Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 360). *)
Lemma NUM75X2196 : 141464002 = S 141464001.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
