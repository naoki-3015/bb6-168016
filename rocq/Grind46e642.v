Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 593). *)
Lemma NUM78X709 : 542105952 = 542105953 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
