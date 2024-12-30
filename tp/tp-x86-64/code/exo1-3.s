	.file	"exo1-3.c"
	.text
	.p2align 4
	.globl	f0
	.type	f0, @function
f0:
	endbr64
	xorl	%eax, %eax
	ret
	.size	f0, .-f0
	.p2align 4
	.globl	f1
	.type	f1, @function
f1:
	endbr64
	movl	%edi, %eax
	ret
	.size	f1, .-f1
	.p2align 4
	.globl	f2
	.type	f2, @function
f2:
	endbr64
	leal	(%rdi,%rsi), %eax
	ret
	.size	f2, .-f2
	.p2align 4
	.globl	f3
	.type	f3, @function
f3:
	endbr64
	addl	%esi, %edi
	leal	(%rdi,%rdx), %eax
	ret
	.size	f3, .-f3
	.p2align 4
	.globl	f4
	.type	f4, @function
f4:
	endbr64
	addl	%esi, %edi
	addl	%edx, %edi
	leal	(%rdi,%rcx), %eax
	ret
	.size	f4, .-f4
	.p2align 4
	.globl	f5
	.type	f5, @function
f5:
	endbr64
	addl	%esi, %edi
	addl	%edx, %edi
	addl	%ecx, %edi
	leal	(%rdi,%r8), %eax
	ret
	.size	f5, .-f5
	.p2align 4
	.globl	f6
	.type	f6, @function
f6:
	endbr64
	addl	%esi, %edi
	addl	%edx, %edi
	addl	%ecx, %edi
	addl	%r8d, %edi
	leal	(%rdi,%r9), %eax
	ret
	.size	f6, .-f6
	.p2align 4
	.globl	f7
	.type	f7, @function
f7:
	endbr64
	addl	%esi, %edi
	movl	8(%rsp), %eax
	addl	%edx, %edi
	addl	%ecx, %edi
	addl	%r8d, %edi
	addl	%r9d, %edi
	addl	%edi, %eax
	ret
	.size	f7, .-f7
	.p2align 4
	.globl	f8
	.type	f8, @function
f8:
	endbr64
	addl	%esi, %edi
	movl	8(%rsp), %eax
	addl	%edx, %edi
	addl	%ecx, %edi
	addl	%r8d, %edi
	addl	%r9d, %edi
	addl	%edi, %eax
	addl	16(%rsp), %eax
	ret
	.size	f8, .-f8
	.p2align 4
	.globl	f9
	.type	f9, @function
f9:
	endbr64
	addl	%esi, %edi
	movl	8(%rsp), %eax
	addl	%edx, %edi
	addl	%ecx, %edi
	addl	%r8d, %edi
	addl	%r9d, %edi
	addl	%edi, %eax
	addl	16(%rsp), %eax
	addl	24(%rsp), %eax
	ret
	.size	f9, .-f9
	.p2align 4
	.globl	f10
	.type	f10, @function
f10:
	endbr64
	addl	%esi, %edi
	movl	8(%rsp), %eax
	addl	%edx, %edi
	addl	%ecx, %edi
	addl	%r8d, %edi
	addl	%r9d, %edi
	addl	%edi, %eax
	addl	16(%rsp), %eax
	addl	24(%rsp), %eax
	addl	32(%rsp), %eax
	ret
	.size	f10, .-f10
	.ident	"GCC: (Ubuntu 9.4.0-1ubuntu1~20.04.2) 9.4.0"
	.section	.note.GNU-stack,"",@progbits
	.section	.note.gnu.property,"a"
	.align 8
	.long	 1f - 0f
	.long	 4f - 1f
	.long	 5
0:
	.string	 "GNU"
1:
	.align 8
	.long	 0xc0000002
	.long	 3f - 2f
2:
	.long	 0x3
3:
	.align 8
4:
