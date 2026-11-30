Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 218). *)
Lemma NUM72X679 : 78435246 = S 78435245.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
