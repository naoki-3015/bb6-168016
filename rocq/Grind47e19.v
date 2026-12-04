Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 7). *)
Lemma NUM79X19 : 32839193990458 = S 32839193990457.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
