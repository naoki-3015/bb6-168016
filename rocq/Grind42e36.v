Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 130). *)
Lemma NUM74X659 : 726254230 = 726254231 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
