Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 203). *)
Lemma NUM72X1166 : 108057421 = 2 * 30366387 + 47324647.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
