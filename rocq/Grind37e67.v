Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 159). *)
Lemma NUM69X749 : 51478800 = 51478802 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
