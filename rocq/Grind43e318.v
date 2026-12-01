Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 385). *)
Lemma NUM75X699 : 132172417 = S 132172416.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
