Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 191). *)
Lemma NUM74X574 : 141986629 = S (S 141986627).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
