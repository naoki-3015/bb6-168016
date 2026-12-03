Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 985). *)
Lemma NUM78X2176 : 65244870 = 65244872 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
