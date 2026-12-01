Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 416). *)
Lemma NUM75X666 : 93886848 = 93886849 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
