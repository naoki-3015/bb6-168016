Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 212). *)
Lemma NUM75X387 : 713880180 = S 713880179.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
