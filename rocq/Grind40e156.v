Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 239). *)
Lemma NUM72X994 : 59395072 = S 59395071.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
