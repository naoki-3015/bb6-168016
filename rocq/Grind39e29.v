Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 35). *)
Lemma NUM71X161 : 690615536 = 690615538 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
