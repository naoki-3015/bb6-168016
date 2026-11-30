Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 157). *)
Lemma NUM72X386 : 273761863 = 273761862 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
