Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 177). *)
Lemma NUM74X182 : 193545171 = 193545173 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
