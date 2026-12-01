Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 462). *)
Lemma NUM75X1572 : 69700465 = S (S 69700463).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
