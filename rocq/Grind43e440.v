Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 495). *)
Lemma NUM75X2000 : 55194104 = S 55194103.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
