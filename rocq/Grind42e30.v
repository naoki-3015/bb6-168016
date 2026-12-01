Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 125). *)
Lemma NUM74X679 : 1026216144 = 1026216146 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
