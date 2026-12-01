Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 158). *)
Lemma NUM74X575 : 320447343 = S 320447342.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
