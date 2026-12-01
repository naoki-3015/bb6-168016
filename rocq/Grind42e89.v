Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 179). *)
Lemma NUM74X188 : 193545167 = 193545169 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
