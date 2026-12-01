Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 131). *)
Lemma NUM74X661 : 726254230 = 2 * 363127113 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
