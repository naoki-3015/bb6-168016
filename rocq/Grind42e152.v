Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 235). *)
Lemma NUM74X971 : 70308101 = 2 * 35154049 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
