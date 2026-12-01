Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 445). *)
Lemma NUM75X2195 : 81177048 = S 81177047.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
