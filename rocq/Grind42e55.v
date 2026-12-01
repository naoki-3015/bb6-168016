Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 148). *)
Lemma NUM74X104 : 490281678 = S 490281677.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
