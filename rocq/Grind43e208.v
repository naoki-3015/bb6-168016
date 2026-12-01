Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 286). *)
Lemma NUM75X729 : 283782430 = S 283782429.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
