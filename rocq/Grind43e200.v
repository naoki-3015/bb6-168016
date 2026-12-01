Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 279). *)
Lemma NUM75X60 : 297937660 = S 297937659.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
