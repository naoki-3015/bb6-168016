Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 960). *)
Lemma NUM78X430 : 68350839 = 68350841 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
